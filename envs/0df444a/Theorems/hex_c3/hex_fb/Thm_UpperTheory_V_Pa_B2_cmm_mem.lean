-- Prove2me | Theorems.hex_c3.hex_fb.Thm_UpperTheory_V_Pa_B2_cmm_mem
-- name    : UpperTheory.V.Pa.B2.cmm_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:30.927485+00:00
-- url     : https://prove2.me/theorems/c3fbf490-b6d7-5542-851e-ff876683b7b0
-- title:
--   B2: cmm mem
-- statement:
--   The B2 construction uses the cmm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L135-L139

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem UpperTheory.V.Pa.B2.cmm_mem (v : F.Vl) {P : Fin k.g → Matrix (Fin n) (Fin n) X} (hP : ∀ j, P j ∈ Ev x.A X n x.a) :
    cmm k X v P ∈ Od x.A X n x.a := by sorry
