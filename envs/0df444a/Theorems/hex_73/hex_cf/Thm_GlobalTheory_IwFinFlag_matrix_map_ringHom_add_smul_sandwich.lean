-- Prove2me | Theorems.hex_73.hex_cf.Thm_GlobalTheory_IwFinFlag_matrix_map_ringHom_add_smul_sandwich
-- name    : GlobalTheory.IwFinFlag.matrix_map_ringHom_add_smul_sandwich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:43:00.507852+00:00
-- url     : https://prove2.me/theorems/73cf9214-116c-5ee6-aff0-e07fcc54d58a
-- title:
--   Iw Fin Flag: matrix map ring Hom add smul sandwich
-- statement:
--   The Iw Fin Flag construction uses the matrix map ring Hom add smul sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalIwasawaDecomposition.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalIwasawaDecomposition.lean#L26-L34

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlaceStatement
import Definitions.hex_63.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlaceStatement
import Definitions.hex_28.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalIwasawaBlockTriangularStatement
import Definitions.hex_ab.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExistsStatement
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicMatrixCoordinatesTriangularStatement
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalIwasawaDecomposition
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.IwFinFlag

theorem GlobalTheory.IwFinFlag.matrix_map_ringHom_add_smul_sandwich {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] {A : Type} [CommRing A]
    (P Q Mi M : Matrix n n A) (X : Matrix n r A) (β b α αi : Matrix r r A) (hP : P = Q * Mi) (hβ : Q * X = X * β)
    (hba : β = b * α) (hm : M * X = X * α) (N : Matrix n n A) (hN : N = Mi * M) (e1 : N = 1) (hα : α * αi = 1) :
    P * X = X * b := by sorry
