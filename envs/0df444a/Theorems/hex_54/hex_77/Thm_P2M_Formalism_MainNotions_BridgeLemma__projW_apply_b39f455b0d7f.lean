-- Prove2me | Theorems.hex_54.hex_77.Thm_P2M_Formalism_MainNotions_BridgeLemma__projW_apply_b39f455b0d7f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__projW_apply_b39f455b0d7f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:34.455612+00:00
-- url     : https://prove2.me/theorems/547754e9-09df-54e6-8043-a3532ad8d7c4
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  proj W apply b39f455b0d7f: P2 M Formalism Main Notions Bridge Lemma  proj W apply b39f455b0d7f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  proj W apply b39f455b0d7f construction uses the P2 M Formalism Main Notions Bridge Lemma  proj W apply b39f455b0d7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L92-L100

import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)

theorem P2M_Formalism_MainNotions_BridgeLemma__projW_apply_b39f455b0d7f (w : (D.sp.X 0).V) (b : (VS D).V) (hb : b ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0))) :
    projWAlt D (D.sp.iXY 0 w + b) = w := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«projW_apply» := P2M_Formalism_MainNotions_BridgeLemma__projW_apply_b39f455b0d7f
