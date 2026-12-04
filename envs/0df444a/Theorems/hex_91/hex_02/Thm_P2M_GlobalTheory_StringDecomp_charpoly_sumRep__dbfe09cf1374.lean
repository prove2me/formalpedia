-- Prove2me | Theorems.hex_91.hex_02.Thm_P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
-- name    : P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:24:04.211374+00:00
-- url     : https://prove2.me/theorems/9102e141-a570-599c-a6f8-2fac0fa2e648
-- title:
--   P2 M Global Theory String Decomp charpoly sum Rep  dbfe09cf1374: P2 M Global Theory String Decomp charpoly sum Rep  dbfe09cf1374
-- statement:
--   The P2 M Global Theory String Decomp charpoly sum Rep  dbfe09cf1374 construction uses the P2 M Global Theory String Decomp charpoly sum Rep  dbfe09cf1374 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L45-L49

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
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

theorem P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374 {a b : ℕ} (ρ : Γ →* GL (Fin a) K) (ρ' : Γ →* GL (Fin b) K) (g : Γ) :
    ((sumRep ρ ρ' g : GL _ _) : Matrix (Fin (a + b)) (Fin (a + b)) K).charpoly =
      ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) K).charpoly *
        ((ρ' g : GL _ _) : Matrix (Fin b) (Fin b) K).charpoly := by sorry

alias «GlobalTheory».«StringDecomp».«charpoly_sumRep'» := P2M_GlobalTheory_StringDecomp_charpoly_sumRep__dbfe09cf1374
