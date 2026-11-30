-- Prove2me | Theorems.hex_cb.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_val_factorial_pred
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.val_factorial_pred
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:57:10.580278+00:00
-- url     : https://prove2.me/theorems/cbd94496-96e3-43e3-a318-d115a09f1daf
-- title:
--   Torsion Bound Cyclotomic: val factorial pred
-- statement:
--   The Torsion Bound Cyclotomic construction uses the val factorial pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MinimalExponentAttained.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/MinimalExponentAttained.lean#L127-L131

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.val_factorial_pred (ℓ : ℕ) (hℓ : ℓ.Prime) (e : ℕ) (he : 1 ≤ e) :
    padicValNat ℓ e.factorial = padicValNat ℓ e + padicValNat ℓ (e - 1).factorial := by sorry
