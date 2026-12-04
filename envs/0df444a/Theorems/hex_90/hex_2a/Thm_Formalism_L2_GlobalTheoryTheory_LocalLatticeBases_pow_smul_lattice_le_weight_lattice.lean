-- Prove2me | Theorems.hex_90.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_smul_lattice_le_weight_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.pow_smul_lattice_le_weight_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:18:09.55915+00:00
-- url     : https://prove2.me/theorems/902ab699-ab7b-50c3-802d-06efb7c7e340
-- title:
--   Local Lattice Bases: pow smul lattice le weight lattice
-- statement:
--   The Local Lattice Bases construction uses the pow smul lattice le weight lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L261-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L261-L273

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
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.pow_smul_lattice_le_weight_lattice (Tt : FormsTied D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (i : ℕ) (hi : i ≤ D.R.m) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + shiftOf (lamT u i) ((D.fm u).tauOf w v)) :
    ∀ x ∈ (D.fm u).S i w, ((D.mem u).A.T : D.what₂.LL) ^ n • x ∈ (D.fm u).Bw i w v := by sorry
