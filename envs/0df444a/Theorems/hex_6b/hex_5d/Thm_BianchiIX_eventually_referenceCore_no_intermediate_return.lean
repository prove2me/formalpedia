-- Prove2me | Theorems.hex_6b.hex_5d.Thm_BianchiIX_eventually_referenceCore_no_intermediate_return
-- name    : BianchiIX.eventually_referenceCore_no_intermediate_return
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T22:50:11.947276+00:00
-- url     : https://prove2.me/theorems/6b5dc166-7e4b-4042-9eb3-c9235e65da8d
-- title:
--   Exclusion of earlier returns near the reference flight
-- statement:
--   For real variables $p,s,a,b,c$, set
--   $$K=a^2+b^2+c^2-2(ab+bc+ca),\qquad S=p^2+s^2,\qquad C=S+K.$$
--   The shear components and wall rates are
--   $$P=Kp-2a^2+b^2+c^2+ab-2bc+ac,$$
--   $$Q=Ks+\sqrt{3}(-b^2+c^2+ab-ac),$$
--   $$r_1=-S+2p,\qquad r_2=-S-p+\sqrt{3}s,\qquad r_3=-S-p-\sqrt{3}s.$$
--   These functions define the normalized vacuum Bianchi IX vector field
--   $(P,Q,r_1a,r_2b,r_3c)$.
--   For $y=(m,u,v,w)\in\mathbb R^4$, define
--   $$K(u,v,w)=u^2+v^2+w^2-2(uv+vw+wu),\qquad \kappa=u(v+w-u),$$
--   $$F_m=-v^2+w^2+u(v-w)-m\kappa,\qquad
--   F_u=\tfrac12(1-m^2-(v-w)^2+u^2)u,$$
--   $$F_v=(m-1-\kappa)v,\qquad F_w=(-m-1-\kappa)w,\qquad
--   F=(F_m,F_u,F_v,F_w),$$
--   and $E(m,v)=(m-1)^2+v^2$.
--
--   For $x=(p,s,a,b,c)$, put
--   $$\psi(p,z)=\frac{\sqrt3\,z}{1+p},\qquad
--   \Pi(x)=(\psi(p,s),\psi(p,a),\psi(p,b),\psi(p,c)).$$
--   For $y=(m,u,v,w)$, set $D(y)=3+m^2+K(u,v,w)$ and
--   $$\Xi_A(y)=\left(A-1,\frac{Am}{\sqrt3},\frac{Au}{\sqrt3},
--   \frac{Av}{\sqrt3},\frac{Aw}{\sqrt3}\right),\qquad
--   \Xi(y)=\Xi_{6/D(y)}(y).$$
--   Write $N(x)=(P,Q,r_1a,r_2b,r_3c)$ for the normalized vector field
--   and $\mathcal C(x)=C(p,s,a,b,c)$ for its constraint.
--
--   The normalized and projective state spaces are $\mathbb R^5$ and $\mathbb R^4$
--   with their finite-product norms. The maps $\Pi,\Xi,D,F$ act on these state spaces.
--
--   For real $k,t$, define the boundary pulse
--   $$\beta_k(t)=(m_k(t),0,v_k(t),0)
--   =\left(1-k\tanh(kt),0,\frac{k}{\cosh(kt)},0\right).$$
--
--   Set
--   $$h_k=\frac{\operatorname{arcosh}k}{k},\qquad
--   T_k=\frac{(k^2+4)\operatorname{arcosh}k}{3k},\qquad
--   d_k=\sqrt{k^2-1},$$
--   $$H_k(t)=\frac{k^2+4}{6}t-\frac13\log\cosh(kt).$$
--   Use the total real conventions $x/0=0$, $\sqrt{x}=\sqrt{\max(x,0)}$,
--   $\log0=0$, and $\log x=\log|x|$ for $x<0$, with
--   $\operatorname{arcosh}x=\log(x+\sqrt{x^2-1})$.
--   Write $\alpha_{x,0}$ for the maximal normalized solution starting at $x$
--   at time zero, with domain $I_{\max}(x,0)$.
--
--   The positive transverse modes and crossing multipliers are
--   $$M_{k,r}(t)=e^{-rt}\cosh(kt),\qquad
--   \mu_u(k)=e^{-k\operatorname{arcosh}k},\qquad
--   \mu_w(k)=e^{-4\operatorname{arcosh}k/k}.$$
--
--   Define the variational velocity with tangent forcing by
--   $$V_k(t,\xi,a)=dF_{\beta_k(t)}\xi+aF(\beta_k(t)).$$
--   For $\xi=(\xi_m,\xi_u,\xi_v,\xi_w)$, set
--   $$J_k(t,\xi)=2(m_k(t)-1)\xi_m+2v_k(t)\xi_v-4v_k(t)\xi_u,$$
--   $$P_k\xi=(\xi_m-\xi_v/d_k,\xi_u,0,\xi_w).$$
--
--   Write $G(y)=6F(y)/D(y)$ for the projective vector field in normalized time.
--
--   Write $X=\mathbb R^5$, $Y=\mathbb R^4$, and let $\alpha_{x,t_0}$ be the
--   maximal solution of $\alpha'=N(\alpha)$ with initial value $x$ at $t_0$
--   and domain $I_{\max}(x,t_0)$. Put
--   $$J_{x,t_0}(t)=d_x\alpha_{x,t_0}(t),\qquad
--   \Psi_{t_0}(y,t)=\Pi(\alpha_{\Xi(y),t_0}(t)),$$
--   $$\mathcal J_{y,t_0}(t)=d\Pi_{\alpha_{\Xi(y),t_0}(t)}
--   \circ J_{\Xi(y),t_0}(t)\circ d\Xi_y.$$
--
--   Define $x_k^-=\Xi(\beta_k(-h_k))$, $x_k^+=\Xi(\beta_k(h_k))$,
--   and the active-wall observable $g(x)=(\Pi(x))_2$, with zero-based indices.
--   For $x_*=\alpha_{x,t_0}(t)$, set
--   $$\rho_{x,t_0,t}=dg_{x_*}(N(x_*)),\qquad
--   \mathscr L_{x,t_0,t}=-\rho_{x,t_0,t}^{-1}dg_{x_*}\circ J_{x,t_0}(t),$$
--   $$\mathscr H_{x,t_0,t}(v)=J_{x,t_0}(t)v+
--   \mathscr L_{x,t_0,t}(v)N(x_*).$$
--   Here $0^{-1}=0$ in the total definitions.
--
--   Define the clock based at entry and the actual projective variation by
--   $$c_k(t)=H_k(t)-H_k(-h_k),\qquad
--   W_k(w,t)=\mathcal J_{\beta_k(-h_k),0}(c_k(t))w.$$
--
--   Let $Z=\mathbb R^3$ with its finite-product norm and define
--   $$e(z_0,z_1,z_2)=(z_0,z_1,1,z_2),\qquad
--   q(m,u,v,w)=(m,u,w),\qquad \chi=\Xi\circ e,$$
--   $$z_k^-=(1+d_k,0,0),\qquad z_k^+=(1-d_k,0,0).$$
--   For $k>1$, let
--   $$A_k(v_0,v_1,v_2)=
--   \left(-v_0+\frac2{d_k}(1-\mu_u(k))v_1,\mu_u(k)v_1,\mu_w(k)v_2\right).$$
--   Suppose $k>1$ and $\tau:Z\to\mathbb R$
--   is continuous at $z_k^-$ with $\tau(z_k^-)=T_k$. Assume that, for all
--   $(z,t)$ sufficiently near $(z_k^-,T_k)$,
--   $$g(\alpha_{\chi(z),0}(t))=1\quad\Longrightarrow\quad\tau(z)=t.$$
--   Then for all $z$ sufficiently near $z_k^-$,
--   $$g(\alpha_{\chi(z),0}(t))\ne1\quad(0<t<\tau(z)).$$
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Dynamics/ReferenceFirstReturn.lean#L141-L165

import Definitions.hex_51.hex_12.Def_BianchiIX_Dynamics_IntegralClock
import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
import Definitions.hex_d7.hex_c4.Def_BianchiIX_Dynamics_ReferencePulse
import Definitions.hex_aa.hex_9b.Def_BianchiIX_Dynamics_ProjectiveRegularity
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_83.hex_b7.Def_BianchiIX_Dynamics_ReferenceReturn
import Definitions.hex_b2.hex_e9.Def_BianchiIX_Dynamics_FlowRegularity
import Definitions.hex_2c.hex_06.Def_BianchiIX_Dynamics_ReferenceEvents
import Definitions.hex_07.hex_c5.Def_BianchiIX_Dynamics_ReferenceActualVariation
import Definitions.hex_1e.hex_f4.Def_BianchiIX_Dynamics_ReferenceSectionMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

theorem BianchiIX.eventually_referenceCore_no_intermediate_return {k : ℝ} (hk : 1 < k)
    {tau : CoreCoordinates → ℝ}
    (hτ : tau (referenceCoreInput k) = referenceNormalizedTime k)
    (hcτ : ContinuousAt tau (referenceCoreInput k))
    (huniq : ∀ᶠ q : CoreCoordinates × ℝ in 𝓝 (referenceCoreInput k, referenceNormalizedTime k),
      projectiveActiveWall (normalizedMaxCurve (coreSectionChart q.1) 0 q.2) = 1 → tau q.1 = q.2) :
    ∀ᶠ z in 𝓝 (referenceCoreInput k), ∀ t ∈ Ioo 0 (tau z),
      projectiveActiveWall (normalizedMaxCurve (coreSectionChart z) 0 t) ≠ 1 := by sorry
