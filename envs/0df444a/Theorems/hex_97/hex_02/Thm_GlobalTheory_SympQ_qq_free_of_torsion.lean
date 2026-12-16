-- Prove2me | Theorems.hex_97.hex_02.Thm_GlobalTheory_SympQ_qq_free_of_torsion
-- name    : GlobalTheory.SympQ.qq_free_of_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:25:57.849413+00:00
-- url     : https://prove2.me/theorems/97028b8c-8462-5e82-89a2-8e5b30f078c2
-- title:
--   Symp Q: qq free of torsion
-- statement:
--   The Symp Q construction uses the qq free of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientFreeRankTwiceDimension.lean#L19-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientFreeRankTwiceDimension.lean#L19-L89

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_1c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientFreeRankTwiceDimension
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.SympQ
open GlobalTheory.Ex

theorem GlobalTheory.SympQ.qq_free_of_torsion {C : Type} [Field C] [IsAlgClosed C] (N : NumD C) {k : ℕ} (hk : (k : C) ≠ 0) (a : ℕ)
    (hdiv : ∀ x : N.A, ∃ y, y ^ k = x)
    (e : (powMonoidHom k : N.A →* N.A).ker ≃* Multiplicative (Fin a → ZMod k)) :
    Nonempty (Qq N k ≃* Multiplicative (Fin (Module.finrank ℤ N.X + (a + Module.finrank ℤ N.X)) → ZMod k)) := by sorry
