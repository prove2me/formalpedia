-- Prove2me | Theorems.hex_70.hex_4d.Thm_YangMills_SpectralAudit_PvmBridge_unboundedIntegral_eq_of_ae_eq
-- name    : YangMills.SpectralAudit.PvmBridge.unboundedIntegral_eq_of_ae_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:50:31.075724+00:00
-- url     : https://prove2.me/theorems/704d75cb-a454-5432-bb34-71cf24fa0150
-- title:
--   Almost-everywhere equality of unbounded spectral integrals
-- statement:
--   Let $P$ be a real projection-valued measure on a complex Hilbert space $H$, and let $x\in H$ with scalar spectral measure $\nu_x$. For measurable functions $f,g:\mathbb R\to\mathbb C$, suppose $x$ lies in the exact square-integrable domain of each unbounded spectral integral and $f=g$ almost everywhere with respect to $\nu_x$. Then the two unbounded spectral integrals applied to $x$ are equal: $$\left(\int f\,dP\right)x=\left(\int g\,dP\right)x.$$
--    The equality is not assumed pointwise on every coordinate; it is sufficient almost everywhere relative to the particular vector’s scalar spectral measure. The theorem makes no spectral-gap or nonvacuum-sector assertion.
-- source:
--   Local adapter obtained from the unbounded truncation construction in Ezzeri Esa, `lean-spectral-theory`, `Spectral/PVM/Unbounded.lean`, revision d19e279f0ab244657f02ce678e8d67fa69e2f407: https://github.com/savarin/lean-spectral-theory/blob/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM/Unbounded.lean . The comparison theorem uses the bounded squared-error identities and truncation equality almost everywhere; this is an added adapter, not a verbatim upstream theorem statement.

import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Theorems.hex_cc.hex_22.Thm_PVM_integral_sub

open MeasureTheory Set Filter Function Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem YangMills.SpectralAudit.PvmBridge.unboundedIntegral_eq_of_ae_eq [CompleteSpace E]
    (E_pvm : PVM E) (f g : ℝ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (x : E) (hxf : x ∈ (E_pvm.unboundedIntegral f hf).domain)
    (hxg : x ∈ (E_pvm.unboundedIntegral g hg).domain)
    (hfg : f =ᵐ[E_pvm.scalarMeasure x] g) :
    E_pvm.unboundedIntegral f hf ⟨x, hxf⟩ =
      E_pvm.unboundedIntegral g hg ⟨x, hxg⟩ := by sorry
