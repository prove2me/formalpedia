-- Prove2me | Theorems.hex_d4.hex_65.Thm_GlobalTheory_Core_Rk_IwArch_hasIwasawa_KArch
-- name    : GlobalTheory.Core.Rk.IwArch.hasIwasawa_KArch
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:30:55.379794+00:00
-- url     : https://prove2.me/theorems/d465ccf7-6400-5874-b9ef-825050bd5621
-- title:
--   Iw Arch: has Iwasawa KArch
-- statement:
--   The Iw Arch construction uses the has Iwasawa KArch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceRealPlace.lean#L265-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceRealPlace.lean#L265-L288

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Matrix Formalism.UG GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwArch
open NumberField GlobalTheory.AdelicU
open scoped TensorProduct

theorem GlobalTheory.Core.Rk.IwArch.hasIwasawa_KArch {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hc : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ) {m : ℕ} {J : Matrix (Fin m) (Fin m) E}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) E} (hQ : Q = dblGram finSumFinEquiv J) (w : InfinitePlace F)
    (b : GL (Fin m) (w.Completion ⊗[F] E)) (ε : Fin m → Bool)
    (hb : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR w.Completion σ) b.1 * Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR w.Completion J * b.1 =
      diagonal fun i => if ε i then 1 else -1) :
    HasIwasawa σ Q (KArch σ Q w b) := by sorry
