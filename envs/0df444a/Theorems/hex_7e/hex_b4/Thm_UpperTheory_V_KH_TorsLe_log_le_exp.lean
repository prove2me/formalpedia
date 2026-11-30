-- Prove2me | Theorems.hex_7e.hex_b4.Thm_UpperTheory_V_KH_TorsLe_log_le_exp
-- name    : UpperTheory.V.KH.TorsLe.log_le_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:34.738596+00:00
-- url     : https://prove2.me/theorems/7eb406a8-2b5d-41ea-b442-219e5f0d5a08
-- title:
--   Tors Le: log le exp
-- statement:
--   The Tors Le construction uses the log le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/LogLeExp.lean#L91-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/LogLeExp.lean#L91-L119

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.V.KH.TorsLe.log_le_exp {M : Type} [AddCommGroup M] {m A s : ℕ} {a σ : ℝ} (hs : 1 ≤ s)
    (hA : (A : ℝ) ≤ Real.exp a) (hσ : (s : ℝ) ≤ Real.exp σ)
    (h : TorsLe M (bound m A s (m + 2))) :
    Real.log (Nat.card (AddCommGroup.torsion M)) ≤ Real.exp (a + (m + 1) * σ + 2 * m) := by sorry
