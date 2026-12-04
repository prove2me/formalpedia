-- Prove2me | Theorems.hex_68.hex_8d.Thm_Formalism_L2_Ker_ambOf_conj
-- name    : Formalism.L2.Ker.ambOf_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:59:13.623767+00:00
-- url     : https://prove2.me/theorems/688d4daa-37ed-5125-9410-0a54334d13b2
-- title:
--   Ker: amb Of conj
-- statement:
--   The Ker construction uses the amb Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThIndEqAmbOfOf.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThIndEqAmbOfOf.lean#L35-L38

import Mathlib
import Definitions.hex_b5.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOf
import Definitions.hex_72.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Outright
import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)

theorem Formalism.L2.Ker.ambOf_conj (hok : s.Ok) (τ : X.Tau) (x : X.E) : X.embC (ambOf s B χ cD).σ₀ τ (star x) = star (X.embC (ambOf s B χ cD).σ₀ τ x) := by sorry
