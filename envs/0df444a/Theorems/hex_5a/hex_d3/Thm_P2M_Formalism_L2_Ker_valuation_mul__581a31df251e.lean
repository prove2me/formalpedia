-- Prove2me | Theorems.hex_5a.hex_d3.Thm_P2M_Formalism_L2_Ker_valuation_mul__581a31df251e
-- name    : P2M_Formalism_L2_Ker_valuation_mul__581a31df251e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:25:19.285906+00:00
-- url     : https://prove2.me/theorems/5ad3cbab-ca02-5f81-9149-f6a0ef626780
-- title:
--   P2 M Formalism L2 Ker valuation mul  581a31df251e: P2 M Formalism L2 Ker valuation mul  581a31df251e
-- statement:
--   The P2 M Formalism L2 Ker valuation mul  581a31df251e construction uses the P2 M Formalism L2 Ker valuation mul  581a31df251e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MlZFacSupport.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MlZFacSupport.lean#L74-L81

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_Formalism_L2_Ker_valuation_mul__581a31df251e (q : ℕ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    LocE.vP P q (a * b) = LocE.vP P q a + LocE.vP P q b := by sorry

alias «Formalism».«L2».«Ker».«valuation_mul₂» := P2M_Formalism_L2_Ker_valuation_mul__581a31df251e
