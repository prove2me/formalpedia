-- Prove2me | Theorems.hex_6a.hex_84.Thm_UpperTheory_chernPower_zsmul_eq_pow_smul
-- name    : UpperTheory.chernPower_zsmul_eq_pow_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:25.896095+00:00
-- url     : https://prove2.me/theorems/6a840923-188f-52a3-997d-685ad00c140f
-- title:
--   Upper Theory: chern Power zsmul eq pow smul
-- statement:
--   The Upper Theory construction uses the chern Power zsmul eq pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ChernPowerZsmulEqPowSmul.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ChernPowerZsmulEqPowSmul.lean#L11-L19

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_f0.hex_09.Def_Development_AutomorphicArithmetic_WhittakerHecke_ChernPowerZsmulEqPowSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G

theorem UpperTheory.chernPower_zsmul_eq_pow_smul :
    ∀ (q : ℕ) {E : Spc} (y : Ht q E 2 1) (m : ℤ) (j : ℕ), cpow q (m • y) j = (m ^ j) • cpow q y j := by sorry
