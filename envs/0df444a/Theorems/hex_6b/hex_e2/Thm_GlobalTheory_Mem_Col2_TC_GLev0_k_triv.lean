-- Prove2me | Theorems.hex_6b.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_k_triv
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.k_triv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:20.114747+00:00
-- url     : https://prove2.me/theorems/6be28fc6-2f46-5c2b-9d19-085d9c20765b
-- title:
--   GLev0: k triv
-- statement:
--   The GLev0 construction uses the k triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L476-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L476-L478

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
variable {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
  (S : StepLevel B.host.F B.host.E B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) T f bad)
  {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
  {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
  (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
  (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g)
include hR

theorem GlobalTheory.Mem.Col2.TC.GLev0.k_triv {i : Fin 2} {v : HeightOneSpectrum (𝓞 B.host.F)} (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) :
    bc (prV (E := B.host.E) v) (k ()) = 1 := by sorry
