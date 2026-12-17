-- Prove2me | Theorems.hex_aa.hex_13.Thm_GlobalTheory_T_galois_invariant_point_descends_to_section
-- name    : GlobalTheory.T.galois_invariant_point_descends_to_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:44:09.061482+00:00
-- url     : https://prove2.me/theorems/aa13ca4a-3c63-5863-8fbf-e960b9b04ab9
-- title:
--   T: galois invariant point descends to section
-- statement:
--   The T construction uses the galois invariant point descends to section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisInvariantPointDescendsToSectionStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisInvariantPointDescendsToSectionStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSection
import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionRationalOfRetractGaloisFixedPoints
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantPointDescendsToSectionStatement
import Theorems.hex_a1.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Semi_nb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_invariant_point_descends_to_section : ∀ (V : Type) [CommRing V] [IsDomain V] [CharZero V], IsIntegrallyClosed V → ∀ (N : Over (Sp V)), IsFinite N.hom → ∀ (nb : TF (R := V) (AlgebraicClosure (FractionRing V)) ⟶ N), (∀ σ : AlgebraicClosure (FractionRing V) ≃ₐ[FractionRing V] AlgebraicClosure (FractionRing V), spMap σ.toAlgHom.toRingHom ≫ nb.left = nb.left) → ∃ s : 𝟙_ (Over (Sp V)) ⟶ N, nb = toUnit _ ≫ s := by sorry
