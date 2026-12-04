-- Prove2me | Theorems.hex_7d.hex_19.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_satEig_eq
-- name    : PositivityTheory.JacquetShalikaLocal.SatakeEigenvalues.satEig_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:11.763605+00:00
-- url     : https://prove2.me/theorems/7d194980-dad9-5843-b736-eb5e09243c3c
-- title:
--   Satake Eigenvalues: sat Eig eq
-- statement:
--   The Satake Eigenvalues construction uses the sat Eig eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/SatakeEigenvalues.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/SatakeEigenvalues.lean#L35-L52

import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_60.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymmetricFunctionAbsoluteValues
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.SatakeEigenvalues
open GLnLocal Iwasawa
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem PositivityTheory.JacquetShalikaLocal.SatakeEigenvalues.satEig_eq {n r : ℕ} (hr : r ≤ n) (z : Fin n → ℂˣ) :
    satEig (Formalism.UG.qV E w) n (Finset.univ.val.map z) r =
      sqrtQ (w.adicCompletion E) ^ (r * (n - r)) * evalAt z (esymmL n r) := by sorry
