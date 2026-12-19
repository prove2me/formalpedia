-- Prove2me | Theorems.hex_86.hex_4c.Thm_UpperTheory_V_Z_Kato_Used_adm
-- name    : UpperTheory.V.Z.Kato.Used.adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:05:32.960495+00:00
-- url     : https://prove2.me/theorems/864c87ca-9a2e-5b46-af87-a53d5e282291
-- title:
--   Used: adm
-- statement:
--   The Used construction uses the adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/KatoTwoOfVanishOrd.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/KatoTwoOfVanishOrd.lean#L8-L37

import Definitions.hex_d5.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoOfUseN
import Definitions.hex_b6.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_AdmissibleTwistByDet
import Definitions.hex_26.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoOfVanishOrd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.Base GlobalTheory.Ord2
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato

theorem UpperTheory.V.Z.Kato.Used.adm {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K]
    [Algebra K Ω] {e N : ℕ} {θ ψ : G ℚ Ω →* (Qbar l)ˣ} {W : G ℚ Ω →* GL (Fin 2) (Qbar l)} (u : Used l Ω K e N θ ψ W)
    {ι : Qbar l ≃+* ℂ} {f : Af.Newform (2 * e + 1)} (hf : f.Att ι (Af.tw W (cycBar ℚ Ω l ^ (-(e : ℤ))))) :
    dt W = θ ∧ GlobalTheory.Ord2.admitted ι e W := by sorry
