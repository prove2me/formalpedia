-- Prove2me | Theorems.hex_ca.hex_af.Thm_WeilDefect_RPB108_DNE27Even_raw_block_of_sesquilinear_coupling
-- name    : WeilDefect.RPB108.DNE27Even.raw_block_of_sesquilinear_coupling
-- status  : Proved
-- author  : @waitingintime
-- created : 2026-10-11T05:25:16.102923+00:00
-- url     : https://prove2.me/theorems/caafd120-c464-47a7-ae96-44d4e572df60
-- title:
--   DNE27 even — Raw form block from local sesquilinear coupling
-- statement:
--   Let F be an algebraic complex sesquilinear form, conjugate-linear in its first argument and linear in its second. Hermitian means F(u,v)=conj(F(v,u)) for every pair. In a complex inner-product space assume F is Hermitian. For four actual columns x_i,sources σ_i, coordinates z and actual v, put X=Σ_i z_i x_i and R=Σ_i z_i σ_i. Assume Q(X+v)=Re F(X+v,X+v), F(x_i,v)=⟨σ_i,v⟩ for every i, and Re F(v,v)=Re B(v,v). Then Q(X+v)=Re F(X,X)+2 Re⟨R,v⟩+Re B(v,v). Realization and restriction are local at the stated vectors.
--
--   Parity: even.
--
--   Exact native statements and definitions are preserved. Constructing the realization attachments for the original Weil form remains unproved future formalization. Complete 1.06 positivity, global continuation and RH are not established.
--
--   Approval/restoration note (2026-10-11): The user confirmed approval and merger of Weil PRs #1 and #2. The published source is now included in approved Weil/main at d2b758dfdd01b40887a3cb97524f29013c74c7ba. All 23 RPB108 component modules were checked byte-for-byte against the publication source. The record is restored within its existing conditional/exact-data scope; no original-form attachment or RH claim is added.
-- source:
--   https://github.com/monocap-tech/weil/blob/ada7948cb459fd21d400cd8f2a92e87672e31f2d/WeilDefect/RPB108/DNE27SesquilinearBlocks.lean#L42-L54; exact native theorem WeilDefect.RPB108.DNE27Even.raw_block_of_sesquilinear_coupling. SHA256 88f270e58bdb9289a00489833f6e2f41d981c7f840049bbfefba3fcc91337dd9. Rational certificates are distinct from original-form realization attachments and analytic/interval-producer replay.
--
--   Approved source promotion: Weil PR #2 was merged into main at d2b758dfdd01b40887a3cb97524f29013c74c7ba after user approval; source bytes match the original publication pin.

import Mathlib
import Definitions.hex_7c.hex_b4.Def_RPB108_DNE27SchurBounds_Even
import Definitions.hex_85.hex_53.Def_RPB108_ThreeGram
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108
open WeilDefect.RPB108.DNE27Even

theorem WeilDefect.RPB108.DNE27Even.raw_block_of_sesquilinear_coupling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ)
    (hherm : ∀ u v, F u v = star (F v u)) (Q : E → ℝ) (B : E → E → ℂ)
    (x source : Fin 4 → E) (z : Fin 4 → ℂ) (v : E)
    (hQ : Q ((∑ i, z i • x i)+v) =
      (F ((∑ i, z i • x i)+v) ((∑ i, z i • x i)+v)).re)
    (hc : ∀ i, F (x i) v = inner ℂ (source i) v)
    (hhigh : (F v v).re = (B v v).re) :
    Q ((∑ i, z i • x i)+v) = (F (∑ i, z i • x i) (∑ i, z i • x i)).re+
      2*(inner ℂ (∑ i, z i • source i) v).re+(B v v).re := by sorry
