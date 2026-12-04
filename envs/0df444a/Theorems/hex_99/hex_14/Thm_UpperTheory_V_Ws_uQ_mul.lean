-- Prove2me | Theorems.hex_99.hex_14.Thm_UpperTheory_V_Ws_uQ_mul
-- name    : UpperTheory.V.Ws.uQ_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:30.122488+00:00
-- url     : https://prove2.me/theorems/991440e1-6bf5-5268-92fb-e05bee897c76
-- title:
--   Ws: u Q mul
-- statement:
--   The Ws construction uses the u Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L16-L18

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R : Type} [CommRing R]

theorem UpperTheory.V.Ws.uQ_mul (x y t x' y' t' : R) : uQ x y t * uQ x' y' t' = uQ (x + x') (y + y') (t + y * x' - x * y' + t') := by sorry
