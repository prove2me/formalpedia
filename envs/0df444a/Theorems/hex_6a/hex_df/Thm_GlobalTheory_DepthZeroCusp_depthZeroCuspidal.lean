-- Prove2me | Theorems.hex_6a.hex_df.Thm_GlobalTheory_DepthZeroCusp_depthZeroCuspidal
-- name    : GlobalTheory.DepthZeroCusp.depthZeroCuspidal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:37:34.317137+00:00
-- url     : https://prove2.me/theorems/6adf75e8-6cf0-5982-b378-656b6f8765dd
-- title:
--   Depth Zero Cusp: depth Zero Cuspidal
-- statement:
--   The Depth Zero Cusp construction uses the depth Zero Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroSupercuspidalCuspidalModule.lean#L274-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroSupercuspidalCuspidalModule.lean#L274-L275

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroCusp
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.OppRad GlobalTheory.PRep
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "φ" => RingHom.mapMatrix (m := Fin n) (PadicInt.toZMod (p := g))
local notation "ι" => RingHom.mapMatrix (m := Fin n) (algebraMap ℤ_[g] ℚ_[g])
variable {P : Matrix (Fin n) (Fin n) ℤ_[g]}

theorem GlobalTheory.DepthZeroCusp.depthZeroCuspidal : ∀ (g : ℕ) [Fact g.Prime], TameGen.DepthZeroCuspidal g := by sorry
