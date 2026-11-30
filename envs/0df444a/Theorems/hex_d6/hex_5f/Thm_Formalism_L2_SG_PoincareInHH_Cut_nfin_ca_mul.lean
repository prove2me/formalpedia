-- Prove2me | Theorems.hex_d6.hex_5f.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfin_ca_mul
-- name    : Formalism.L2.SG.PoincareInHH.Cut.nfin_ca_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:43:38.012242+00:00
-- url     : https://prove2.me/theorems/d65fbecb-07d5-5626-a32c-d9f555e69740
-- title:
--   Cut: nfin ca mul
-- statement:
--   The Cut construction uses the nfin ca mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L309-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L309-L341

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {X u}

theorem Formalism.L2.SG.PoincareInHH.Cut.nfin_ca_mul {n n' : X.B.I.Gf} (hn : n ∈ X.NfinU u) (hn' : n' ∈ X.NfinU u) (a : Fin D.R.rS) :
    hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat (n * n') *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) =
      hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) +
        hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n' *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) := by sorry
