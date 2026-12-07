-- Prove2me | Theorems.hex_8d.hex_ad.Thm_PositivityTheory_Rg_BcB_G3_StructP_rho_injective
-- name    : PositivityTheory.Rg.BcB.G3.StructP.rho_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:17.14616+00:00
-- url     : https://prove2.me/theorems/8dade7f2-df83-582b-9d08-82b361fb3d72
-- title:
--   Struct P: rho injective
-- statement:
--   The Struct P construction uses the rho injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PStruct.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PStruct.lean#L136-L143

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_9b.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PStruct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.StructP
variable {E : Type} [Field E] {n : ℕ} (N : Matrix (Fin n) (Fin n) E)
variable {F : Type} [Field F] [Algebra F E] {K : Fac N.charpoly → Type} [∀ Q, Field (K Q)] [∀ Q, Algebra F (K Q)]
  (j : ∀ Q : Fac N.charpoly, K Q →+* AdjoinRoot Q.1)
variable (hs : N.charpoly.Separable)
  (hj : ∀ Q x, j Q (algebraMap F (K Q) x) = AdjoinRoot.of Q.1 (algebraMap F E x))

theorem PositivityTheory.Rg.BcB.G3.StructP.rho_injective : Function.Injective (rho N j hs hj) := by sorry
