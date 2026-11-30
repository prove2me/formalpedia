-- Prove2me | Theorems.hex_9c.hex_97.Thm_SNumbers_bernsteinNumber_le_gelfandNumber
-- name    : SNumbers.bernsteinNumber_le_gelfandNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T05:16:53.157042+00:00
-- url     : https://prove2.me/theorems/9c97e6a8-26d5-5b07-a7bc-30c5695380a9
-- title:
--   SNumbers: bernstein Number le gelfand Number
-- statement:
--   **Direct bound: Bernstein ≤ Gelfand**, `bₙ(S) ≤ cₙ(S)`.
--
--   A sharp, direct bound, with constant `1`. It follows at once from the
--   extremality of the Bernstein numbers among injective strict `s`-number sequences
--   (`bernsteinNumber_le_of_injective_strict`), since the Gelfand numbers are both
--   injective (`injective_gelfandNumber`) and a strict `s`-number sequence
--   (`isStrictSNumberSequence_gelfandNumber`).
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Inequalities.lean#L151-L154
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Inequalities.lean#L151-L154

module
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Definitions.hex_fc.hex_99.Def_SNumbers_SingularValuesFinDim
public import Definitions.hex_ce.hex_de.Def_BasicResults_GarlingGordon
public import Definitions.hex_4b.hex_d9.Def_BasicResults_KadetsSnobar
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Definitions.hex_89.hex_07.Def_SNumbers_Inequalities
set_option autoImplicit true
@[expose] public section
public section
universe u
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem SNumbers.bernsteinNumber_le_gelfandNumber (S : X →L[𝕜] Y) (n : ℕ) :
    bernsteinNumber S n ≤ gelfandNumber S n := by sorry
