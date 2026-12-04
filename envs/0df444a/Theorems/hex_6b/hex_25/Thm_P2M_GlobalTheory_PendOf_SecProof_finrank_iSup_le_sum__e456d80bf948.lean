-- Prove2me | Theorems.hex_6b.hex_25.Thm_P2M_GlobalTheory_PendOf_SecProof_finrank_iSup_le_sum__e456d80bf948
-- name    : P2M_GlobalTheory_PendOf_SecProof_finrank_iSup_le_sum__e456d80bf948
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:56:14.169129+00:00
-- url     : https://prove2.me/theorems/6b253d62-181d-50c8-9d6d-2a6ba8cd4e4f
-- title:
--   P2 M Global Theory Pend Of Sec Proof finrank i Sup le sum  e456d80bf948: P2 M Global Theory Pend Of Sec Proof finrank i Sup le sum  e456d80bf948
-- statement:
--   The P2 M Global Theory Pend Of Sec Proof finrank i Sup le sum  e456d80bf948 construction uses the P2 M Global Theory Pend Of Sec Proof finrank i Sup le sum  e456d80bf948 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L15-L28

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut

theorem P2M_GlobalTheory_PendOf_SecProof_finrank_iSup_le_sum__e456d80bf948 {R V ι : Type} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    [Fintype ι] (S : ι → Submodule R V) :
    finrank R (⨆ i, S i : Submodule R V) ≤ ∑ i, finrank R (S i) := by sorry

alias «GlobalTheory».«PendOf».«SecProof».«finrank_iSup_le_sum'» := P2M_GlobalTheory_PendOf_SecProof_finrank_iSup_le_sum__e456d80bf948
