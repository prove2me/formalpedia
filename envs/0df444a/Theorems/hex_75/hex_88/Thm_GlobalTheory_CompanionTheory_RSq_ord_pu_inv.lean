-- Prove2me | Theorems.hex_75.hex_88.Thm_GlobalTheory_CompanionTheory_RSq_ord_pu_inv
-- name    : GlobalTheory.CompanionTheory.RSq.ord_pu_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:23.333552+00:00
-- url     : https://prove2.me/theorems/75880429-7236-5cc5-8624-ebf72b3e2886
-- title:
--   RSq: ord pu inv
-- statement:
--   The RSq construction uses the ord pu inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalType.lean#L184-L187

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSum
import Definitions.hex_f7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift toReal)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSq
open GroundTheory.Automorphic.AdelicGLn GroundTheory.Automorphic.GL2Classical

theorem GlobalTheory.CompanionTheory.RSq.ord_pu_inv (h0 : B0) {v v' : Pl} (hv : v' ≠ v) {P : ℚˣ} (hP : (P : ℚ) = (pOf v : ℕ)) :
    ord (((pu v' P)⁻¹ : (Qv v')ˣ) : Qv v') = 0 := by sorry
