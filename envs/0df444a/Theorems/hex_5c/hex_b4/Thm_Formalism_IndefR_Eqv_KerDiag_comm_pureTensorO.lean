-- Prove2me | Theorems.hex_5c.hex_b4.Thm_Formalism_IndefR_Eqv_KerDiag_comm_pureTensorO
-- name    : Formalism.IndefR.Eqv.KerDiag.comm_pureTensorO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:42.708663+00:00
-- url     : https://prove2.me/theorems/5cb4f65b-a571-5efd-a0d0-8ce45766469e
-- title:
--   Ker Diag: comm pure Tensor O
-- statement:
--   The Ker Diag construction uses the comm pure Tensor O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/KerDiag.lean#L46-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/KerDiag.lean#L46-L106

import Definitions.hex_76.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EquivIoYOf
import Definitions.hex_38.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ThetaFinsetSum
import Definitions.hex_ce.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_KerDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem Formalism.IndefR.Eqv.KerDiag.comm_pureTensorO (hψ : IsStdChar D ψ (-1)) (θ : InfFam D) (hθ : IsInfFam θ)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (W : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ))
    (hW : ∀ τ z g, IsThetaFunO ψ S T g → W (Datum.dRho (heisO ψ S T) θ τ z g) = Datum.dRho (heisO ψ S T) θ τ z (W g))
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (P : MvPolynomial (FVar D T.rank S.rank) ℂ) :
    W (pureTensorO ψ θ S T sS sT BS BT f P) = pureTensorO ψ θ S T sS sT BS BT (W f) P := by sorry
