-- Prove2me | Theorems.hex_af.hex_0f.Thm_Formalism_L2_G_StabilizerCardinality_twStab0Tie_of_tied
-- name    : Formalism.L2.G.StabilizerCardinality.twStab0Tie_of_tied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:18.332179+00:00
-- url     : https://prove2.me/theorems/af0f7b6b-d18d-59d3-948b-e196d903d0ac
-- title:
--   Stabilizer Cardinality: tw Stab0 Tie of tied
-- statement:
--   The Stabilizer Cardinality construction uses the tw Stab0 Tie of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean#L47-L49

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.StabilizerCardinality.twStab0Tie_of_tied (D : D7) {inQ : D.what₂.Tup → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F) → Prop}
    (T : Formalism.L2.Herm.TwChTied D inQ) : TwStab0Tie D := by sorry
