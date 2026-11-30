-- Prove2me | Theorems.hex_c2.hex_86.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:04:55.739254+00:00
-- url     : https://prove2.me/theorems/c286cb25-3c78-4e20-b758-8f5843b34682
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows size Sum ac98f0a2f2a6: P2 M Formalism Main Notions Bridge Lemma  rows size Sum ac98f0a2f2a6
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows size Sum ac98f0a2f2a6 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows size Sum ac98f0a2f2a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L129-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean#L129-L179

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6 (X : TermTie D) {u u' : D.what₂.Word} (hE : wordPairEntriesInLattice X u u') (hrd : 0 < D.host.rdE)
    (hf : 0 < D.R.f) (S : Finset (GramM D)) (sg : GramM D → ℝ) (hsg : ∀ Z ∈ S, 1 ≤ sg Z) (B : ℝ) (hB : 1 ≤ B)
    (hterm : ∀ Z ∈ S, ∃ t : D.s.Term u u', D.s.Gterm t ≠ 0 ∧ D.s.relevant t ∧ ZEquiv (termGramMatrix X t) Z)
    (hred : ∀ Z ∈ S, ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
      ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ B * sg Z ^ 4)
    (e : ℝ) (he : 12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ e) :
    ∑ Z ∈ S, sg Z ^ (-e) ≤ ((41 : ℝ) ^ D.R.f * B ^ 3) ^ ((D.R.rS + 1) ^ 2) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_sizeSum» := P2M_Formalism_MainNotions_BridgeLemma__rows_sizeSum_ac98f0a2f2a6
