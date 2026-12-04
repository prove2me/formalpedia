-- Prove2me | Theorems.hex_78.hex_92.Thm_P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
-- name    : P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:24:28.443665+00:00
-- url     : https://prove2.me/theorems/78925fc3-e62d-5bf2-8e44-9e8dded82dfd
-- title:
--   P2 M Global Theory String Decomp charpoly zero  e799215b9cf6: P2 M Global Theory String Decomp charpoly zero  e799215b9cf6
-- statement:
--   The P2 M Global Theory String Decomp charpoly zero  e799215b9cf6 construction uses the P2 M Global Theory String Decomp charpoly zero  e799215b9cf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L55-L57

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {Γ : Type} [Group Γ] {K : Type} [Field K]

theorem P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6 {m : ℕ} (hm : m = 0) (M : Matrix (Fin m) (Fin m) K) : M.charpoly = 1 := by sorry

alias «GlobalTheory».«StringDecomp».«charpoly_zero'» := P2M_GlobalTheory_StringDecomp_charpoly_zero__e799215b9cf6
