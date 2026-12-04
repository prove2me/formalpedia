-- Prove2me | Theorems.hex_b2.hex_5d.Thm_GlobalTheory_PdvKm_shapeDeg_last
-- name    : GlobalTheory.PdvKm.shapeDeg_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:24:07.256634+00:00
-- url     : https://prove2.me/theorems/b25dcf8c-e4a1-5f31-8761-6da5bbbb713c
-- title:
--   Pdv Km: shape Deg last
-- statement:
--   The Pdv Km construction uses the shape Deg last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L579-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L579-L586

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]

theorem GlobalTheory.PdvKm.shapeDeg_last {n N : ℕ} (hn : 0 < n) (sz : Fin N → ℕ) (hsz : ∀ i, sz i ≤ n) :
    Formalism.GradedWeylDivisibility.shapeDeg sz (⟨n - 1, by omega⟩ : Fin n) = (Finset.univ.filter fun i => sz i = n).card := by sorry
