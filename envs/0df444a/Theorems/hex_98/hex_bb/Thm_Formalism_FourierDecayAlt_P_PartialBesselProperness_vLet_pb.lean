-- Prove2me | Theorems.hex_98.hex_bb.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_vLet_pb
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.vLet_pb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:00.917403+00:00
-- url     : https://prove2.me/theorems/98bb5ab1-e4c1-58cc-aae7-6c05488d766e
-- title:
--   Partial Bessel Properness: v Let pb
-- statement:
--   The Partial Bessel Properness construction uses the v Let pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L622-L659
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L622-L659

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
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.vLet_pb (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    (hzS : B0.z = D.castV e (liftVec k p ρ Bj.z)) {Ht : B.Mat k n → (Wq →L[ℂ] Wp)} (hHt : CkOn ⊤ (GV k n) Ht)
    {Cs : Set (B.Mat k n)} (hCs : IsCompact Cs) (hS : ∀ g ∈ B.GV k n, g ∉ Cs → Ht g = 0) {U : Set (B.Mat k n)}
    (hU : IsOpen U) (hv : VanishL Bj e (PBG.Kr B0 Ht) U) (i : ℕ) (hi : i ≤ n) (l : C.Letter) (ε : Fin 2)
    {y : B.Mat k n} (hyU : y ∈ U) (hy : y ∈ GV k n) (hD : Dmin k n B0.z B0.z' y ⟨i, by omega⟩ ≠ 0) :
    D.vLet k n B0.z B0.z' i hi l ε (PBQ.pbF Bj B0 e Ht) y =
      PBQ.pbF Bj B0 e (D.vLet k n B0.z B0.z' i hi l ε Ht) y := by sorry
