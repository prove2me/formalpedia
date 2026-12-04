-- Prove2me | Theorems.hex_bd.hex_58.Thm_UpperTheory_V_Ws_isLow_uQ
-- name    : UpperTheory.V.Ws.isLow_uQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:45.665651+00:00
-- url     : https://prove2.me/theorems/bd580832-2e14-5805-b02d-f1133fdd27af
-- title:
--   Ws: is Low u Q
-- statement:
--   The Ws construction uses the is Low u Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L29-L33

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

theorem UpperTheory.V.Ws.isLow_uQ (x y t : R) : IsLow (uQ x y t) := by sorry
