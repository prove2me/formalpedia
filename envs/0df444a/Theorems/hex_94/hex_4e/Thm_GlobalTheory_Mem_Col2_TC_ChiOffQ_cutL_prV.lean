-- Prove2me | Theorems.hex_94.hex_4e.Thm_GlobalTheory_Mem_Col2_TC_ChiOffQ_cutL_prV
-- name    : GlobalTheory.Mem.Col2.TC.ChiOffQ.cutL_prV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:21:01.429307+00:00
-- url     : https://prove2.me/theorems/944e7415-41d8-5cf5-b9be-32f9788a29ea
-- title:
--   Chi Off Q: cut L pr V
-- statement:
--   The Chi Off Q construction uses the cut L pr V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L45-L55

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
open Formalism.UG.P
variable {F : Type} {iF : Field F} [NumberField F] {E : Type} {iE : Field E} [NumberField E]
  {iA : Algebra F E} {n : Type} [Fintype n] [DecidableEq n]
open Classical

theorem GlobalTheory.Mem.Col2.TC.ChiOffQ.cutL_prV (l : List (HeightOneSpectrum (𝓞 F))) (w : HeightOneSpectrum (𝓞 F))
    (x : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    bc (prV (E := E) w) (cutL l x) = if w ∈ l then 1 else bc (prV (E := E) w) x := by sorry
