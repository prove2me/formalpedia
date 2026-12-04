-- Prove2me | Theorems.hex_88.hex_7a.Thm_Formalism_L2_Ker_loc_of_dvd
-- name    : Formalism.L2.Ker.loc_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:57:50.486336+00:00
-- url     : https://prove2.me/theorems/887a8612-0069-55f2-9ce8-38321efc17c7
-- title:
--   Ker: loc of dvd
-- statement:
--   The Ker construction uses the loc of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L476-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L476-L487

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

theorem Formalism.L2.Ker.loc_of_dvd (M : Submodule (𝓞 E) W) (Q : HeightOneSpectrum (𝓞 E)) {c n : ℕ} (hc : (c : E) ≠ 0) {x : W} (hn : (n : E) • x ∈ M)
    {t ε r : 𝓞 E} (ht : t ∉ Q.asIdeal) (hr : t * ε = ((c : 𝓞 E) * (n : 𝓞 E)) * r) : (c : E)⁻¹ • (ε • x) ∈ localization₂ Q.asIdeal M := by sorry
