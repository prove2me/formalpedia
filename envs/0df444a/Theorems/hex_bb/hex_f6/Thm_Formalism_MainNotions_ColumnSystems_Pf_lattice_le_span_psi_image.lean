-- Prove2me | Theorems.hex_bb.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_lattice_le_span_psi_image
-- name    : Formalism.MainNotions.ColumnSystems.Pf.lattice_le_span_psi_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T05:46:48.82851+00:00
-- url     : https://prove2.me/theorems/bbf6ad61-5a53-5ade-8385-203b1e93a5a4
-- title:
--   Pf: lattice le span psi image
-- statement:
--   The Pf construction uses the lattice le span psi image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L15-L46

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.lattice_le_span_psi_image {D : Formalism.BasicNotions.D7} (hA2 : Formalism.MainNotions.CovariantDegrees.HyperplaneRank D) (hA3 : Formalism.MainNotions.CovariantDegrees.DefiniteRankOne D) {p : ℕ} [Fact p.Prime]
    (S : UniformizedDVR p O) (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (hJ : ∀ k, J k ≤ N) :
    YjtZ O (r := r) LL J M ≤ Submodule.span O (psiR (KK O) LL '' sAll LL J M) := by sorry
