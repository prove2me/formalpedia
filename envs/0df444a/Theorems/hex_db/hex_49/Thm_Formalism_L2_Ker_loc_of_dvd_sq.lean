-- Prove2me | Theorems.hex_db.hex_49.Thm_Formalism_L2_Ker_loc_of_dvd_sq
-- name    : Formalism.L2.Ker.loc_of_dvd_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:59:33.614989+00:00
-- url     : https://prove2.me/theorems/db499ce8-2c00-588d-9f14-d2614b1a3244
-- title:
--   Ker: loc of dvd sq
-- statement:
--   The Ker construction uses the loc of dvd sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L489-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L489-L505

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem Formalism.L2.Ker.loc_of_dvd_sq (M : Submodule (𝓞 E) W) (Q : HeightOneSpectrum (𝓞 E)) {c : ℕ} (hc : (c : E) ≠ 0) {x : W}
    (hx : (c : E) • x ∈ localization₂ Q.asIdeal M) {t ε r : 𝓞 E} (ht : t ∉ Q.asIdeal) (hr : t * (1 - ε) = ((c : 𝓞 E) * (c : 𝓞 E)) * r) :
    (c : E)⁻¹ • (ε • x - x) ∈ localization₂ Q.asIdeal M := by sorry
