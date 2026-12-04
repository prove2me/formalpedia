-- Prove2me | Theorems.hex_7a.hex_c2.Thm_GlobalTheory_HeightCounting_FormsStep_eLop_idem
-- name    : GlobalTheory.HeightCounting.FormsStep.eLop_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:20:57.593579+00:00
-- url     : https://prove2.me/theorems/7ac2d466-f791-5add-a242-15bc3a184bab
-- title:
--   Forms Step: e Lop idem
-- statement:
--   The Forms Step construction uses the e Lop idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L43-L44

import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckePolyMulCentralIdempotentMulGenericProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
variable (D : D7) (S : RatDat D.ntw)

theorem GlobalTheory.HeightCounting.FormsStep.eLop_idem (j : ℕ) : eLop D S j * eLop D S j = eLop D S j := by sorry
