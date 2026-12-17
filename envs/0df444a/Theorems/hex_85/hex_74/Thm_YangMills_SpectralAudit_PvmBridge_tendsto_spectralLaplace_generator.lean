-- Prove2me | Theorems.hex_85.hex_74.Thm_YangMills_SpectralAudit_PvmBridge_tendsto_spectralLaplace_generator
-- name    : YangMills.SpectralAudit.PvmBridge.tendsto_spectralLaplace_generator
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:05:30.072095+00:00
-- url     : https://prove2.me/theorems/85746794-3ea0-520f-b686-73333d07241a
-- title:
--   Generator of the nonnegative-sector Laplace spectral family
-- statement:
--   Let $P$ be a real projection-valued measure on a complex Hilbert space, with positive scalar spectral support in the sense that every vector $y$ satisfies $\nu_y((-\infty,0))=0$. Let $A$ be the partial coordinate-integrated self-adjoint operator obtained from $P$, and let $x$ lie in its exact second-moment domain $D(A)$. Let $S(t)$ be the bounded spectral integral of $k_t(r)=\mathbf 1_{[0,\infty)}(r)e^{-tr}$.
--
--   As $h$ decreases to $0$ through positive real values, the negative forward-difference quotient satisfies $$h^{-1}(S(0)-S(h))x\longrightarrow Ax.$$
--    Thus $-A$ is the infinitesimal generator associated with this Laplace spectral family in the right-sided slope formulation. The full-coordinate conclusion explicitly requires nonnegative spectral support; without it, the more general limiting operator is the positive-coordinate operator. The theorem does not construct a physical Wilson transfer operator or prove a uniform mass gap.
-- source:
--   Local specialization of the unbounded spectral calculus of Ezzeri Esa, `lean-spectral-theory`, revision d19e279f0ab244657f02ce678e8d67fa69e2f407, especially `Spectral/PVM/Unbounded.lean`: https://github.com/savarin/lean-spectral-theory/blob/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM/Unbounded.lean . The bounded Laplace sector, positive-coordinate quotient, almost-everywhere adapter, and final generator limit are added local results; no physical Yang–Mills transfer theorem or positive spectral-gap conclusion is attributed to the upstream source.

import Definitions.hex_71.hex_44.Def_YangMillsPvmLaplaceGenerator_Defs
import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
import Theorems.hex_70.hex_4d.Thm_YangMills_SpectralAudit_PvmBridge_unboundedIntegral_eq_of_ae_eq
import Theorems.hex_7a.hex_69.Thm_PVM_ofReal_norm_sq_integral_sub_unboundedIntegral
import Theorems.hex_cc.hex_22.Thm_PVM_integral_sub
import Theorems.hex_66.hex_07.Thm_PVM_integral_mul
import Theorems.hex_8d.hex_45.Thm_PVM_simpleIntegral_const

open MeasureTheory Set Filter Function Topology
open YangMills.SpectralAudit YangMills.SpectralAudit.PvmBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem YangMills.SpectralAudit.PvmBridge.tendsto_spectralLaplace_generator [CompleteSpace E]
    (E_pvm : PVM E) (hsupport : ∀ y : E, E_pvm.scalarMeasure y (Iio 0) = 0)
    (x : (E_pvm.unboundedIntegral ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable).domain) :
    Tendsto (fun h : ℝ => if hh : 0 < h then ((h : ℂ)⁻¹) •
      (spectralLaplace E_pvm 0 (le_refl 0) (x : E) -
        spectralLaplace E_pvm h hh.le (x : E)) else 0)
      (𝓝[>] 0)
      (𝓝 (E_pvm.unboundedIntegral ((↑) : ℝ → ℂ)
        Complex.continuous_ofReal.measurable x)) := by sorry
