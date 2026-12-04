-- Prove2me | Theorems.hex_5f.hex_5e.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_sE_mem_S
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.sE_mem_S
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:53:52.470634+00:00
-- url     : https://prove2.me/theorems/5f5e3b22-4e34-5b3a-ad79-49c68865e08f
-- title:
--   Partial Bessel Properness: s E mem S
-- statement:
--   The Partial Bessel Properness construction uses the s E mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L60-L64

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.sE_mem_S (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (x : PBQ.XP k p ρ) :
    sE Bj e x ∈ Sset k n (D.castV e (liftVec k p ρ Bj.z)) := by sorry
