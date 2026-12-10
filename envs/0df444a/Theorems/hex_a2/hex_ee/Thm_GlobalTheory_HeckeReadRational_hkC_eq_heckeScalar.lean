-- Prove2me | Theorems.hex_a2.hex_ee.Thm_GlobalTheory_HeckeReadRational_hkC_eq_heckeScalar
-- name    : GlobalTheory.HeckeReadRational.hkC_eq_heckeScalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:11:18.980301+00:00
-- url     : https://prove2.me/theorems/a2ee2de3-f7f6-558f-a8ba-9c6c729cfd8d
-- title:
--   Hecke Read Rational: hk C eq hecke Scalar
-- statement:
--   The Hecke Read Rational construction uses the hk C eq hecke Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalHeckeReadAsCosetSums.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRationalHeckeReadAsCosetSums.lean#L22-L24

import Mathlib
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseEmbeddingReadingEvalAdelicFunction
import Definitions.hex_af.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalHeckeScalars
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalHeckeReadAsCosetSums
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.DIV Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeReadRational
open Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.HeckeReadRational.hkC_eq_heckeScalar {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (i : Fin D.R.m) (P : Formalism.L2.DIV.Pl D.host.E) (k : ℕ) : hkC R i P k = heckeScalar R i P k := by sorry
