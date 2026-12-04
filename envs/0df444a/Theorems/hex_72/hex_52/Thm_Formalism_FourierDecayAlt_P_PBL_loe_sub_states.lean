-- Prove2me | Theorems.hex_72.hex_52.Thm_Formalism_FourierDecayAlt_P_PBL_loe_sub_states
-- name    : Formalism.FourierDecayAlt.P.PBL.loe_sub_states
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:04.086698+00:00
-- url     : https://prove2.me/theorems/7252e41d-cd6c-5ddb-b2b3-75ddee636636
-- title:
--   PBL: loe sub states
-- statement:
--   The PBL construction uses the loe sub states property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeSubStates.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeSubStates.lean#L24-L38

import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Definitions.hex_b8.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeSubStates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}

theorem Formalism.FourierDecayAlt.P.PBL.loe_sub_states {ι ι' : Type} [Fintype ι] [Fintype ι'] (Y : Finset α) (g : ι → ι') (hg : Function.Injective g)
    (K : ι' → α → α → ℂ) (hK : ∀ j, TB.PSDOn Y (K j)) :
    Loe Y (fun x y => ∑ i, K (g i) x y) (fun x y => ∑ j, K j x y) := by sorry
