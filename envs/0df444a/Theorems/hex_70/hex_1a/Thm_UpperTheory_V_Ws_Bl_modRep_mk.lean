-- Prove2me | Theorems.hex_70.hex_1a.Thm_UpperTheory_V_Ws_Bl_modRep_mk
-- name    : UpperTheory.V.Ws.Bl.modRep_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:41.600902+00:00
-- url     : https://prove2.me/theorems/701a40ca-9819-5166-ab86-42b6d3aa9eaf
-- title:
--   Bl: mod Rep mk
-- statement:
--   The Bl construction uses the mod Rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/BlockDiagonalOrdinaryGSpRep.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/BlockMatrixPlaces/BlockDiagonalOrdinaryGSpRep.lean#L46-L46

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_BlockDiagonalOrdinaryGSpRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Bl
variable (A : Type) [CommRing A] [IsLocalRing A] (T : Type) [AddCommGroup T] [Module A T]
variable {A T} {Γ : Type} [Group Γ] (ρ : Representation A Γ T)

theorem UpperTheory.V.Ws.Bl.modRep_mk (n : ℕ) (g : Γ) (x : T) : modRep ρ n g ((lev A T n).mkQ x) = (lev A T n).mkQ (ρ g x) := by sorry
