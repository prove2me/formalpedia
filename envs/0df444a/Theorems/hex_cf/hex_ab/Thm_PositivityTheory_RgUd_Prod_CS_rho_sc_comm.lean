-- Prove2me | Theorems.hex_cf.hex_ab.Thm_PositivityTheory_RgUd_Prod_CS_rho_sc_comm
-- name    : PositivityTheory.RgUd.Prod.CS.rho_sc_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:52.500375+00:00
-- url     : https://prove2.me/theorems/cfab4118-cbb4-5a93-bfc4-02ffb06c7f96
-- title:
--   CS: rho sc comm
-- statement:
--   The CS construction uses the rho sc comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/CentralGenerators/CentralSubGen.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/CentralGenerators/CentralSubGen.lean#L23-L25

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_90.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralGenerators_CentralSubGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.CS
variable {k : Type} [Field k]

theorem PositivityTheory.RgUd.Prod.CS.rho_sc_comm {n : ℕ} (A : GRep k n) (y : kˣ) (g : GL (Fin n) k) (v : A.V) :
    A.ρ (sc n y) (A.ρ g v) = A.ρ g (A.ρ (sc n y) v) := by sorry
