-- Prove2me | Theorems.hex_b6.hex_98.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_rhs_zero
-- name    : Formalism.L2.SG.Pf.Carrier.CarPinVt.rhs_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:17.915173+00:00
-- url     : https://prove2.me/theorems/b698149f-7268-5e98-aeb8-fa6535456df0
-- title:
--   Car Pin Vt: rhs zero
-- statement:
--   The Car Pin Vt construction uses the rhs zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L170-L184

import Mathlib
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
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
open scoped InnerProductSpace ComplexConjugate Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.L2.SG.Pf.Carrier.CarPinVt.rhs_zero (S : Formalism.FourierDecayAlt.C.HidaSetting D.host.E Wp Wq)
    (T : ∀ j : Fin S.f, Formalism.FourierDecayAlt.D.LevTower S.G.k S.G.r (Wp (S.pl j)) (Wq (S.pl j)))
    (f : ∀ j : Fin S.f, Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r → (Wq (S.pl j) →L[ℂ] Wp (S.pl j)))
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → Formalism.FourierDecayAlt.B.Mat S.G.k S.G.r)
    (p q : Formalism.FourierDecayAlt.TB.Pt D.host.E)
    (h : (∃ j, Real.sqrt (Formalism.FourierDecayAlt.C.nLoc S.G.k S.G.r S.fr (S.pd j).G (Formalism.FourierDecayAlt.C.loc (S.σ j) p)) = 0 ∨
      Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ j (Formalism.FourierDecayAlt.C.loc (S.σ j) p) = 0) ∨
      (∃ j, Real.sqrt (Formalism.FourierDecayAlt.C.nLoc S.G.k S.G.r S.fr (S.pd j).G (Formalism.FourierDecayAlt.C.loc (S.σ j) q)) = 0 ∨
      Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ j (Formalism.FourierDecayAlt.C.loc (S.σ j) q) = 0)) :
    ∏ v, ((√(Formalism.FourierDecayAlt.C.nLoc S.G.k S.G.r S.fr (S.pd v).G (Formalism.FourierDecayAlt.C.loc (S.σ v) p)) *
          √(Formalism.FourierDecayAlt.C.nLoc S.G.k S.G.r S.fr (S.pd v).G (Formalism.FourierDecayAlt.C.loc (S.σ v) q)) : ℝ) : ℂ) *
        inner ℂ (Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ v (Formalism.FourierDecayAlt.C.loc (S.σ v) q))
          (Formalism.FourierDecayAlt.JC.vecPlace S T f ν' m₀ v (Formalism.FourierDecayAlt.C.loc (S.σ v) p)) = 0 := by sorry
