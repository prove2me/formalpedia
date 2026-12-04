-- Prove2me | Theorems.hex_6d.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_matching_move_mem_level
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.matching_move_mem_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:33:43.632241+00:00
-- url     : https://prove2.me/theorems/6dd873a2-0188-54ce-bbfd-09b75cbf0c4f
-- title:
--   S0: matching move mem level
-- statement:
--   The S0 construction uses the matching move mem level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L196-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L196-L225

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.matching_move_mem_level {A : AtTTied u} (K : ClsTied u i hi) (v : (D.mem u).A.vT)
    (c c1 c2 c3 : (D.mem u).C.cls i) (γ γ2 γd : GL (Fin (D.R.N i)) D.host.E)
    (η η2 δ : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ κ2 κd : K.lev.U)
    (hη : ∀ v', v' ≠ (A.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1)
    (hη2 : ∀ v', v' ≠ (A.eV v).1 → bc (prV (E := D.host.E) v') η2.1 = 1)
    (hδ : bc (prV (E := D.host.E) (A.eV v).1) δ.1 = 1)
    (h1 : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * (K.y c1).1 = (K.y c).1 * η.1 * κ.1)
    (h2 : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ2 * (K.y c3).1 = (K.y c2).1 * η2.1 * κ2.1)
    (h3 : (K.y c).1 * δ.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γd * (K.y c2).1 * κd.1)
    (hloc : bc (prV (E := D.host.E) (A.eV v).1) ((K.y c3).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ2⁻¹ * γd⁻¹ * γ) * (K.y c1).1) ∈ K.lev.Uloc (A.eV v).1) :
    η2.1⁻¹ * κd.1 * η.1 ∈ K.lev.U := by sorry
