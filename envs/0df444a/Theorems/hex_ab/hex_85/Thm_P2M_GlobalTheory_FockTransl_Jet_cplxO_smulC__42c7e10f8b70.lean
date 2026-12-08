-- Prove2me | Theorems.hex_ab.hex_85.Thm_P2M_GlobalTheory_FockTransl_Jet_cplxO_smulC__42c7e10f8b70
-- name    : P2M_GlobalTheory_FockTransl_Jet_cplxO_smulC__42c7e10f8b70
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:43:37.801484+00:00
-- url     : https://prove2.me/theorems/ab85d344-882d-595f-9cd7-96948d24a0a6
-- title:
--   P2 M Global Theory Fock Transl Jet cplx O smul C  42c7e10f8b70: P2 M Global Theory Fock Transl Jet cplx O smul C  42c7e10f8b70
-- statement:
--   The P2 M Global Theory Fock Transl Jet cplx O smul C  42c7e10f8b70 construction uses the P2 M Global Theory Fock Transl Jet cplx O smul C  42c7e10f8b70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationOperatorMultiplierAntilinear.lean#L45-L48

import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationOperatorMultiplierAntilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex
variable {D : D7}

theorem P2M_GlobalTheory_FockTransl_Jet_cplxO_smulC__42c7e10f8b70 {m n : ℕ} (s : Matrix (Fin n) (Fin n) ℂ) (t : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (x : Matrix (Fin m) (Fin n) ℂ) : cplxO s t (c • x) = c • cplxO s t x := by sorry

alias «GlobalTheory».«FockTransl».«Jet».«cplxO_smulC'» := P2M_GlobalTheory_FockTransl_Jet_cplxO_smulC__42c7e10f8b70
