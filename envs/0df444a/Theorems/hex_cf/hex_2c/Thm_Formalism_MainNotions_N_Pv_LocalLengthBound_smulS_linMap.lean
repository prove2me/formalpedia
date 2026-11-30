-- Prove2me | Theorems.hex_cf.hex_2c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_linMap
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.smulS_linMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:07:56.799135+00:00
-- url     : https://prove2.me/theorems/cf2c8134-12b9-5b37-8dd8-cae1ab558a5c
-- title:
--   Local Length Bound: smul S lin Map
-- statement:
--   The Local Length Bound construction uses the smul S lin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSDivMem.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSDivMem.lean#L27-L34

import Mathlib
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.smulS_linMap {V' : Type} [AddCommGroup V'] [Module LL V'] (Φ : V →ₗ[LL] V') {m : ℤ}
    {f : ℤ → V} (hf : LB m f) (g : PowerSeries LL) (k : ℤ) :
    Φ (smulS g f k) = smulS g (fun j => Φ (f j)) k := by sorry
