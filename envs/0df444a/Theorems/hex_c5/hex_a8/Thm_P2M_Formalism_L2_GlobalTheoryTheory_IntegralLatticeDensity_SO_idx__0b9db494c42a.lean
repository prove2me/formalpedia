-- Prove2me | Theorems.hex_c5.hex_a8.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:30:09.693997+00:00
-- url     : https://prove2.me/theorems/c5a883f5-1d86-587e-b30f-2499b3fc81db
-- title:
--   P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO idx  0b9db494c42a: P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO idx  0b9db494c42a
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO idx  0b9db494c42a construction uses the P2 M Formalism L2 Global Theory Theory Integral Lattice Density SO idx  0b9db494c42a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PStdOK.lean#L332-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PStdOK.lean#L332-L336

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)

theorem P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a : relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
    (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) ≠ 0 := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«IntegralLatticeDensity».«SO».«idx₁» := P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a
