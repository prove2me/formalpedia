-- Prove2me | Theorems.hex_6b.hex_9a.Thm_Formalism_L2_PairingIndexBounds_Ent_fock_product_holds
-- name    : Formalism.L2.PairingIndexBounds.Ent.fock_product_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:35:59.597218+00:00
-- url     : https://prove2.me/theorems/6b9ab704-860f-553c-8c67-254524e43a22
-- title:
--   Ent: fock product holds
-- statement:
--   The Ent construction uses the fock product holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L78-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/CoefficientProductHolds.lean#L78-L94

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.L2.G.Model.TS

theorem Formalism.L2.PairingIndexBounds.Ent.fock_product_holds : FockProd := by sorry
