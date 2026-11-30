-- Prove2me | Theorems.hex_af.hex_2e.Thm_Formalism_L2_SG_Pf_CarrierSz_pNe_of
-- name    : Formalism.L2.SG.Pf.CarrierSz.pNe_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:20.207669+00:00
-- url     : https://prove2.me/theorems/af2ece33-3196-502e-9dfb-633e173c0623
-- title:
--   Carrier Sz: p Ne of
-- statement:
--   The Carrier Sz construction uses the p Ne of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L246-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean#L246-L249

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.L2.SG.Pf.CarrierSz.pNe_of (S : C.HidaSetting E Wp Wq) (hDel : 0 < S.G.Del) (hv0 : ∀ x, 0 ≤ S.G.vlast x)
    (hb : ∀ x j, 1 ≤ j → j ≤ 2 * S.G.r + 2 → 1 ≤ S.G.b x j) (hl : S.l + 2 ≤ S.G.k) :
    ∀ v, ∀ Y ∈ (S.G.place (S.pl v)).cutI S.l, (S.G.place (S.pl v)).P Y ≠ 0 := by sorry
