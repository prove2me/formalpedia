-- Prove2me | Theorems.hex_9c.hex_fa.Thm_LateralTheory_Q_SChainPf_cm_comp
-- name    : LateralTheory.Q.SChainPf.cm_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:44:33.517624+00:00
-- url     : https://prove2.me/theorems/9cfa13c0-4026-5101-8609-9ca010b82787
-- title:
--   SChain Pf: cm comp
-- statement:
--   The SChain Pf construction uses the cm comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SChainPf.lean#L50-L55

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SChainPf
variable {A : Type} [CommRing A]

theorem LateralTheory.Q.SChainPf.cm_comp {G H K : Type} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (m : ℕ)
    (z : Ch A G m) : cm A (g.comp f) m z = cm A g m (cm A f m z) := by sorry
