-- Prove2me | Theorems.hex_cc.hex_e1.Thm_GlobalTheory_Chain_RealLine_Semi_conj_compact
-- name    : GlobalTheory.Chain.RealLine.Semi.conj_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:27:21.264395+00:00
-- url     : https://prove2.me/theorems/cce13cfd-de2e-573c-b035-c634587ff2c8
-- title:
--   Semi: conj compact
-- statement:
--   The Semi construction uses the conj compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealIntertwinerContractionOnePlace.lean#L136-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealIntertwinerContractionOnePlace.lean#L136-L159

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealLine GlobalTheory.Chain.RealLine.Semi
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} [DecidableEq D.what₂.Tau]
omit [DecidableEq D.what₂.Tau]

theorem GlobalTheory.Chain.RealLine.Semi.conj_compact (M : DSModel V S) (τ : D.what₂.Tau) {k : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hk : k ∈ Formalism.REAL.Kset (M.ε τ)) : (M.fr τ)⁻¹ * k * M.fr τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) ∧
      M.rep τ ((M.fr τ)⁻¹ * k * M.fr τ) = M.σ τ k := by sorry
