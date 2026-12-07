-- Prove2me | Theorems.hex_cb.hex_2f.Thm_UpperTheory_V_Pa_B2_isLocallyConstant_rho1_of_algebraMap_pow_eq_zero
-- name    : UpperTheory.V.Pa.B2.isLocallyConstant_rho1_of_algebraMap_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:57.204529+00:00
-- url     : https://prove2.me/theorems/cb2fb80d-6479-51f7-8224-920a6533a8b3
-- title:
--   B2: is Locally Constant rho1 of algebra Map pow eq zero
-- statement:
--   The B2 construction uses the is Locally Constant rho1 of algebra Map pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L154-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L154-L173

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.B2
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} {x : NP F n} (k : Kap x) (X : Type) [CommRing X] [Algebra x.A X]

theorem UpperTheory.V.Pa.B2.isLocallyConstant_rho1_of_algebraMap_pow_eq_zero (m : ℕ) (hm : algebraMap x.A X (x.t ^ m) = 0) : IsLocallyConstant (k.ρ1 X) := by sorry
