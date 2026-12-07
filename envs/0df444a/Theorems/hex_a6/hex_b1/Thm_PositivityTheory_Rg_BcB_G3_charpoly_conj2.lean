-- Prove2me | Theorems.hex_a6.hex_b1.Thm_PositivityTheory_Rg_BcB_G3_charpoly_conj2
-- name    : PositivityTheory.Rg.BcB.G3.charpoly_conj2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:06:34.475104+00:00
-- url     : https://prove2.me/theorems/a6b18d72-d507-5864-93ed-f08cfef64d47
-- title:
--   G3: charpoly conj2
-- statement:
--   The G3 construction uses the charpoly conj2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/TwistedTraceFormulaEllipticExpansion.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/TwistedTraceFormulaEllipticExpansion.lean#L38-L41

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_IsTransl
import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyTwConj
import Definitions.hex_97.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_MassOfCharpoly
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_2d.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TwistedTraceFormulaEllipticExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open GlobalTheory.BCT.FibStable PositivityTheory.Rg.BcB.G8
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.G3.charpoly_conj2 (w : Pl E) (g y : GLw a w × GLw b w) :
    (nrmL a w (g⁻¹ * y * th2 a b w g).1).val.charpoly = (nrmL a w y.1).val.charpoly ∧
      (nrmL b w (g⁻¹ * y * th2 a b w g).2).val.charpoly = (nrmL b w y.2).val.charpoly := by sorry
