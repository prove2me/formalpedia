-- Prove2me | Theorems.hex_97.hex_3d.Thm_GlobalTheory_AutFunCompare_mem_unipRad_idem
-- name    : GlobalTheory.AutFunCompare.mem_unipRad_idem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:49:31.384153+00:00
-- url     : https://prove2.me/theorems/973d44c4-b917-5f01-a9df-af1a7c1ca2f7
-- title:
--   Aut Fun Compare: mem unip Rad idem
-- statement:
--   The Aut Fun Compare construction uses the mem unip Rad idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L264-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsCuspFunIffConstTerm.lean#L264-L313

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
variable (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.AutFunCompare.mem_unipRad_idem {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) E) (L : Matrix (Fin r) (Fin V.rank) E)
    (hL : L * C = 1) (g : GA hc V) :
    g ∈ unipRad hc V (AF F) (colSpan V C) ↔
      ((HA.mat _ hc.sig V.gram g).1 - 1) * (C * L).map (inclR (F := F) (AF F)) = 0 ∧
      (1 - (C * L).map (inclR (F := F) (AF F))) * ((HA.mat _ hc.sig V.gram g).1 - 1) *
        (1 - adj hc V ((C * L).map (inclR (F := F) (AF F)))) = 0 := by sorry
