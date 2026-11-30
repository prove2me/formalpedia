-- Prove2me | Theorems.hex_d1.hex_13.Thm_UpperTheory_V_X_CobOn_mono
-- name    : UpperTheory.V.X.CobOn.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:32.510021+00:00
-- url     : https://prove2.me/theorems/d1131685-5f44-59f1-b5ab-e344cae2a615
-- title:
--   Cob On: mono
-- statement:
--   The Cob On construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDefs.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDefs.lean#L64-L66

import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.X
variable {O : Type} [CommRing O]
variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module O M]

theorem UpperTheory.V.X.CobOn.mono {θ : Γ →* Oˣ} {z : Γ → O} {D D' : Subgroup Γ} (h : CobOn θ z D) (hD : D' ≤ D) : CobOn θ z D' := by sorry
