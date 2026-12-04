-- Prove2me | Theorems.hex_ad.hex_05.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_local_dual_lattice_iff__da00d873599a
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_local_dual_lattice_iff__da00d873599a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:46:57.605735+00:00
-- url     : https://prove2.me/theorems/ad05a668-dd01-5523-ba4c-5428fb89d864
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 mem local dual lattice iff  da00d873599a: P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 mem local dual lattice iff  da00d8
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 mem local dual lattice iff  da00d873599a construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases S0 mem local dual lattice iff  da00d873599a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L99-L106

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_local_dual_lattice_iff__da00d873599a (K : ClsTied u i hi) (c : (D.mem u).C.cls i) (v : HeightOneSpectrum (𝓞 D.host.F))
    (x : Fin (D.R.N i) → D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :
    x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v) (Ld D u i hi c) ↔
      (((bc (prV (E := D.host.E) v) (K.y c).1)⁻¹ : GL (Fin (D.R.N i)) _) :
          Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) _) *ᵥ x ∈
        latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
          (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«S0».«mem_local_dual_lattice_iff'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_local_dual_lattice_iff__da00d873599a
