-- Prove2me | Theorems.hex_8a.hex_5f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_basis_change_mem_elementary
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.basis_change_mem_elementary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:17:55.152346+00:00
-- url     : https://prove2.me/theorems/8a5f9abb-6885-544b-abd0-608f075f347d
-- title:
--   Local Lattice Bases: basis change mem elementary
-- statement:
--   The Local Lattice Bases construction uses the basis change mem elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L118-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L118-L194

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.basis_change_mem_elementary (Tt : FormsTied D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (v : (D.mem u).A.vT)
    (τ : D.what₂.Tau) (i : ℕ) (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (B B' : GL (Fin (D.R.N i)) D.host.E)
    (hB : IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B)
    (hB' : IsLocBasis (D.mem u).A.T (Lk Tt.atT i hi v c : Set _) B') :
    (((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map (embT D τ) ∈
        bwA_EO (bwA_Ow D w) (D.R.N i) ∧
      ((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map (embT D τ)).det ∈
        bwA_Ow D w ∧
      ((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map (embT D τ)).det ≠ 0 ∧
      ((D.mem u).A.T : ℂ) *
        (((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map
          (embT D τ)).det)⁻¹ ∈ bwA_Ow D w := by sorry
