-- Prove2me | Theorems.hex_68.hex_3d.Thm_GlobalTheory_Core_Rk_IP_Cartan_commute_of_mem_Kmax
-- name    : GlobalTheory.Core.Rk.IP.Cartan.commute_of_mem_Kmax
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:29:06.730847+00:00
-- url     : https://prove2.me/theorems/683d6650-f77b-5e04-a2a8-1bb79c424c4c
-- title:
--   Cartan: commute of mem Kmax
-- statement:
--   The Cartan construction uses the commute of mem Kmax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledCartanInvolutionCommuteMaximalCompact.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledCartanInvolutionCommuteMaximalCompact.lean#L57-L64

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.IP.Cartan
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
variable {D : D7} {θ : InfFam D}

theorem GlobalTheory.Core.Rk.IP.Cartan.commute_of_mem_Kmax (hθ : IsInfFam θ) {V : HSp D} {a : GL (Fin V.rank) (AE D)} (τ : D.what₂.Tau)
    (hd : ((compAt θ τ a.1)ᴴ * gramAt D V τ * compAt θ τ a.1) * ((compAt θ τ a.1)ᴴ * gramAt D V τ * compAt θ τ a.1) = 1)
    {g : GA D V} (hg : g ∈ Kmax V a) :
    Commute (Formalism.MainNotions.StandardLattice.infMat D.sp.cm.sig V.gram (θ τ) g) (frameInv θ V a τ) := by sorry
