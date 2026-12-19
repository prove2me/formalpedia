-- Prove2me | Theorems.hex_a3.hex_47.Thm_LanglandsFunctorialityGeneral_ckpss_standard_transfer_nd
-- name    : LanglandsFunctorialityGeneral.ckpss_standard_transfer_nd
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-06T22:50:23.499669+00:00
-- url     : https://prove2.me/theorems/a3472b70-8413-5300-9238-a8d958bfe3f1
-- title:
--   Milestone — CKPSS (2004) standard transfer for globally generic cuspidal data on split classical groups (nondegenerate form)
-- statement:
--   ## Milestone — CKPSS standard transfer (2004, Theorem 1.1), nondegenerate form
--
--   **Statement.** For a number field (`hNumberField`) and a globally generic cuspidal
--   automorphic representation $\pi$ of a split classical group (`hClassical`,
--   `hCuspidal`, `hGeneric`), the standard dual embedding into $GL(N)$
--   (`hStandardTarget`, `hStandardEmbedding`) admits a weak transfer — under the same
--   two nondegeneracy hypotheses as the goal (`hND`: the target side hosts an
--   automorphic representation; `hLocal`: the $L$-homomorphism's images of the
--   source's unramified parameters are realized placewise by automorphic target
--   representations).
--
--   The published `ckpss_standard_transfer` shared the goal's defect — the
--   interface's unconstrained types and slots admit a setup with an empty target
--   representation type (or empty automorphy, or arbitrary parameter data), meeting
--   all hypotheses with no transfer — and is restated here with the same repair.
--   CKPSS prove the transfer for genuine data via converse theorems; in this
--   interface the statement is the faithful target of that proof. (Replaces the published statement, which was false as stated: the interface leaves every type and condition unconstrained, so a setup with an empty target representation type met all hypotheses and admitted no transfer; the old node is deprecated.)
-- source:
--   J. W. Cogdell, H. H. Kim, I. I. Piatetski-Shapiro, and F. Shahidi, “Functoriality for the classical groups,” Publications Mathématiques de l’IHÉS 99 (2004), 163–233, Theorem 1.1, https://doi.org/10.1007/s10240-004-0020-z

import Definitions.hex_9a.hex_bf.Def_GlobalLanglandsSetup

namespace LanglandsFunctorialityGeneral

/-- **Milestone — CKPSS standard transfer (2004, Theorem 1.1), nondegenerate form.**
For a number field (`hNumberField`) and a globally generic cuspidal automorphic
representation `π` of a split classical group (`hClassical`, `hCuspidal`,
`hGeneric`), the standard dual embedding into $GL(N)$ (`hStandardTarget`,
`hStandardEmbedding`) admits a weak transfer — under the same nondegeneracy
hypotheses as the goal: the target side hosts at least one automorphic
representation (`hND`), and the $L$-homomorphism's images of the source's
unramified parameters are realized placewise by automorphic target representations
(`hLocal`).

The published `ckpss_standard_transfer` shared the goal's defect — the interface's
unconstrained types and slots admit a setup with an empty target representation
type (or empty automorphy, or arbitrary parameter data), meeting all hypotheses
with no transfer — and is restated here with the same two hypotheses that repair
the goal.  CKPSS prove the transfer for genuine data via converse theorems; in
this interface the statement is the faithful target of that proof. -/
theorem ckpss_standard_transfer_nd
    {Place SourceLGroup TargetLGroup : Type}
    [Group SourceLGroup] [Group TargetLGroup]
    (D : GlobalLanglandsSetup Place SourceLGroup TargetLGroup)
    (hK : D.baseFieldIsGlobal)
    (hNumberField : D.baseFieldIsNumberField)
    (hH : D.sourceIsConnectedReductive)
    (hG : D.targetIsConnectedReductive)
    (hQuasiSplit : D.targetIsQuasiSplit)
    (hLHom : D.lHomSatisfiesLanglandsConditions)
    (hClassical : D.sourceIsSplitClassical)
    (hStandardTarget : D.targetIsStandardGeneralLinearGroup)
    (hStandardEmbedding : D.standardDualEmbedding)
    (π : D.SourceRep)
    (hND : ∃ Pi0 : D.TargetRep, D.targetIsAutomorphic Pi0)
    (hLocal : ∀ v : Place, v ∉ D.sourceRamified π →
      ∃ Pi' : D.TargetRep, D.targetIsAutomorphic Pi' ∧ v ∉ D.targetRamified Pi' ∧
        ∃ g : TargetLGroup,
          D.targetParameter Pi' v = g * D.lHom (D.sourceParameter π v) * g⁻¹)
    (hπ : D.sourceIsAutomorphic π)
    (hCuspidal : D.sourceIsCuspidal π)
    (hGeneric : D.sourceIsGloballyGeneric π) :
    ∃ Pi : D.TargetRep,
      D.targetIsAutomorphic Pi ∧ IsWeakTransfer D π Pi := by
  sorry

end LanglandsFunctorialityGeneral
