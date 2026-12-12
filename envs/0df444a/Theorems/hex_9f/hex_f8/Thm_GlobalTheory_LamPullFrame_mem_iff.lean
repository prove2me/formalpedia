-- Prove2me | Theorems.hex_9f.hex_f8.Thm_GlobalTheory_LamPullFrame_mem_iff
-- name    : GlobalTheory.LamPullFrame.mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:17:03.173702+00:00
-- url     : https://prove2.me/theorems/9ff8eaeb-834a-5389-ac6a-6857f18b253a
-- title:
--   Lam Pull Frame: mem iff
-- statement:
--   The Lam Pull Frame construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertHomCompatible.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertHomCompatible.lean#L176-L178

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_fa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatible
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_Algebraise_Rel_mem_iff
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_CMLattice_mem_iff
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ea.hex_e4.Thm_GlobalTheory_KeyKa_KosBasis_mem_iff
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_UnifCompare_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LamPullFrame
open GlobalTheory.ProdUnifSq
variable {g : ℕ} {A : Over (Sp ℂ)} [GrpObj A] [IsCommMonObj A]
omit [IsCommMonObj A]

theorem GlobalTheory.LamPullFrame.mem_iff {M₀ M : LB A.left} (u₀ : HolUnif A M₀ g) (u : HolUnif A M g) (hex : u.ex = u₀.ex)
    (z : Fin g → ℂ) : z ∈ u.Λ ↔ z ∈ u₀.Λ := by sorry
