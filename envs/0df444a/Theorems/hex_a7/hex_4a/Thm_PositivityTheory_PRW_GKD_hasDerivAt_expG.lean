-- Prove2me | Theorems.hex_a7.hex_4a.Thm_PositivityTheory_PRW_GKD_hasDerivAt_expG
-- name    : PositivityTheory.PRW.GKD.hasDerivAt_expG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:21:52.409486+00:00
-- url     : https://prove2.me/theorems/a74a389e-0e54-519f-97f0-ec3006193472
-- title:
--   GKD: has Deriv At exp G
-- statement:
--   The GKD construction uses the has Deriv At exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/LieSkew.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/LieSkew.lean#L34-L46

import Mathlib
import Definitions.hex_7a.hex_ab.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_PairingL2
import Definitions.hex_c5.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasDerivAtLpOfDominated
import Definitions.hex_cc.hex_0d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_LieSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.GKD
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.PRW.GKD.hasDerivAt_expG {φ : GA E a → ℂ} (hφ : φ ∈ Sm E a) (X : Lie E a) (x : GA E a) (t : ℝ) :
    HasDerivAt (fun s => φ (x * infGL E a (expG X s))) (lieD X φ (x * infGL E a (expG X t))) t := by sorry
