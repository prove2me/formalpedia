-- Prove2me | Theorems.hex_5e.hex_e4.Thm_GroundTheory_Global_Elliptic_existsUnique_normalized
-- name    : GroundTheory.Global.Elliptic.existsUnique_normalized
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:58.461354+00:00
-- url     : https://prove2.me/theorems/5ee443b6-31f2-5e19-9498-92d73cfdc30d
-- title:
--   Elliptic: exists Unique normalized
-- statement:
--   The Elliptic construction uses the exists Unique normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L262-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L262-L278

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
attribute [instance] CMCurve.isElliptic
variable {K}
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.existsUnique_normalized (E : CMCurve K) :
    ∃! ι : 𝓞 K ≃+* isogEnd E.curve,
      ∀ a : 𝓞 K, endConst E.curve (ι a) = σ (algebraMap (𝓞 K) K a) := by sorry
